/-
Changes of height of a thickened surface which put the ends of a link at standard heights.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.TubeIntersection.Sign
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.MixedLemmas.Skein.EndCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Standard heights

The ends of a link of a marked surface lie over the marked points at arbitrary heights, only the
order of the heights over one marked point matters.  Here the heights of all ends are moved to
`1, 2, …, k` by a diffeomorphism of the thickened surface, which depends smoothly on the heights.

## Main definitions

* `MixedLemmas.Skein.changeHeight`: the maps `(x, h) ↦ (x, φ (h + c x))` of the thickened surface.
* `MixedLemmas.Skein.IsIncreasing`: heights which increase over each marked point.
* `MixedLemmas.Skein.standardHeights`: the change of heights for a list of marked points.

## Main results

* `MixedLemmas.Skein.exists_lineHeights`: increasing diffeomorphisms of the line which take `k`
  heights to `1, 2, …, k` and depend smoothly on them.
* `MixedLemmas.Skein.standardHeights_apply`: the ends go to the heights `1, 2, …, k`.
* `MixedLemmas.Skein.exists_diffeomorph_standardHeights`: the change of heights is an orientation
  preserving diffeomorphism.
* `MixedLemmas.Skein.contMDiffOn_standardHeights`: it depends smoothly on the heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-! ### The line -/

section Line

variable {n : ℕ}

/-- The slope of `heightMap H` outside the interval from the first to the last height. -/
def heightSlope (H : Fin (n + 1) → ℝ) : ℝ :=
  (1 + ∑ i : Fin n, (H i.succ - H i.castSucc) ^ 2)⁻¹

/-- The function of the line which takes the heights `H 0 < H 1 < … < H n` to `1, 2, …, n + 1`. -/
def heightMap (H : Fin (n + 1) → ℝ) (h : ℝ) : ℝ :=
  1 + heightSlope H * (h - H 0) + ∑ i : Fin n,
    (1 - heightSlope H * (H i.succ - H i.castSucc)) * SmoothReparam.step (H i.castSucc) (H i.succ) h

/-- The slope is positive. -/
theorem heightSlope_pos (H : Fin (n + 1) → ℝ) : 0 < heightSlope H :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The coefficients of `heightMap` are nonnegative. -/
theorem heightSlope_mul_le (H : Fin (n + 1) → ℝ) (i : Fin n) :
    heightSlope H * (H i.succ - H i.castSucc) ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i : Fin n => (H i.succ - H i.castSucc) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [heightSlope, inv_mul_le_one₀ (by
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  nlinarith [sq_nonneg (H i.succ - H i.castSucc - 1)]

/-- The heights go to the first natural numbers. -/
theorem heightMap_apply {H : Fin (n + 1) → ℝ} (hH : StrictMono H) (j : Fin (n + 1)) :
    heightMap H (H j) = j + 1 := by
  induction j using Fin.induction with
  | zero =>
    have h0 : ∀ i : Fin n, SmoothReparam.step (H i.castSucc) (H i.succ) (H 0) = 0 := fun i =>
      SmoothReparam.step_of_le (hH i.castSucc_lt_succ) (hH.monotone (Fin.zero_le _))
    simp [heightMap, h0]
  | succ j ih =>
    have h : heightMap H (H j.succ) - heightMap H (H j.castSucc) = 1 := by
      have hs : ∀ i : Fin n, SmoothReparam.step (H i.castSucc) (H i.succ) (H j.succ) -
          SmoothReparam.step (H i.castSucc) (H i.succ) (H j.castSucc) = if i = j then 1 else 0 := by
        intro i
        have hi := hH i.castSucc_lt_succ
        rcases lt_trichotomy i j with hij | rfl | hij
        · rw [if_neg hij.ne,
            SmoothReparam.step_of_ge hi (hH.monotone (Fin.succ_le_succ_iff.2 hij.le)),
            SmoothReparam.step_of_ge hi (hH.monotone (Fin.succ_le_castSucc_iff.2 hij)), sub_self]
        · rw [if_pos rfl, SmoothReparam.step_of_ge hi le_rfl, SmoothReparam.step_of_le hi le_rfl,
            sub_zero]
        · rw [if_neg hij.ne',
            SmoothReparam.step_of_le hi (hH.monotone (Fin.succ_le_castSucc_iff.2 hij)),
            SmoothReparam.step_of_le hi (hH.monotone (Fin.castSucc_le_castSucc_iff.2 hij.le)),
            sub_self]
      rw [heightMap, heightMap, add_sub_add_comm, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, hs, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
      ring
    rw [← sub_add_cancel (heightMap H (H j.succ)) (heightMap H (H j.castSucc)), h, ih]
    simp [add_comm]

/-- The derivative of `heightMap`. -/
theorem hasDerivAt_heightMap (H : Fin (n + 1) → ℝ) (h : ℝ) :
    HasDerivAt (heightMap H) (heightSlope H + ∑ i : Fin n,
      (1 - heightSlope H * (H i.succ - H i.castSucc)) *
        deriv (SmoothReparam.step (H i.castSucc) (H i.succ)) h) h := by
  have h₁ := (((hasDerivAt_id h).sub_const (H 0)).const_mul (heightSlope H)).const_add 1
  rw [mul_one] at h₁
  exact h₁.add (HasDerivAt.fun_sum fun i _ => (SmoothReparam.hasDerivAt_step _ _ h).const_mul _)

/-- The function `heightMap` has a positive derivative. -/
theorem deriv_heightMap_pos {H : Fin (n + 1) → ℝ} (hH : StrictMono H) (h : ℝ) :
    0 < deriv (heightMap H) h := by
  rw [(hasDerivAt_heightMap H h).deriv]
  exact add_pos_of_pos_of_nonneg (heightSlope_pos H) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.2 (heightSlope_mul_le H i))
      (SmoothReparam.deriv_step_nonneg (hH i.castSucc_lt_succ) h))

/-- The function `heightMap` tends to `±∞` at `±∞`. -/
theorem tendsto_heightMap (H : Fin (n + 1) → ℝ) :
    Tendsto (heightMap H) atTop atTop ∧ Tendsto (heightMap H) atBot atBot := by
  have hc := fun i => sub_nonneg.2 (heightSlope_mul_le H i)
  constructor
  · refine tendsto_atTop_add_right_of_le _ 0 ?_ fun h => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (SmoothReparam.step_nonneg _ _ h)
    exact tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop (heightSlope_pos H))
  · refine tendsto_atBot_add_right_of_ge _ (∑ i : Fin n,
      (1 - heightSlope H * (H i.succ - H i.castSucc))) ?_ fun h => Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hc i) (SmoothReparam.step_le_one _ _ h)
    exact tendsto_atBot_add_const_left _ _
      ((tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot (heightSlope_pos H))

/-- The function `heightMap` is smooth in the heights and the variable. -/
theorem contDiffOn_heightMap :
    ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × ℝ => heightMap q.1 q.2)
      ({H | StrictMono H} ×ˢ univ) := by
  have hH : ∀ i, ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × ℝ => q.1 i := fun i => by fun_prop
  have hs : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × ℝ => heightSlope q.1 :=
    (contDiff_const.add (ContDiff.sum fun i _ => ((hH _).sub (hH _)).pow 2)).inv fun q =>
      (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'
  refine ContDiffOn.add (contDiff_const.add (hs.mul (contDiff_snd.sub (hH 0)))).contDiffOn
    (ContDiffOn.sum fun i _ => ?_)
  exact (contDiff_const.sub (hs.mul ((hH _).sub (hH _)))).contDiffOn.mul
    (Real.smoothTransition.contDiff.comp_contDiffOn ((contDiff_snd.sub (hH _)).contDiffOn.div
      ((hH _).sub (hH _)).contDiffOn fun q hq => (sub_pos.2 (hq.1 i.castSucc_lt_succ)).ne'))

/-- **Standard heights on the line.**  There is a family of increasing diffeomorphisms of the
line, depending smoothly on `k` heights, which takes the heights to `1, 2, …, k`. -/
theorem exists_lineHeights (k : ℕ) : ∃ φ : (Fin k → ℝ) → ℝ → ℝ,
    ContDiffOn ℝ ∞ (fun q : (Fin k → ℝ) × ℝ => φ q.1 q.2) ({H | StrictMono H} ×ˢ univ) ∧
    ∀ H, StrictMono H → (∀ h, 0 < deriv (φ H) h) ∧ Tendsto (φ H) atTop atTop ∧
      Tendsto (φ H) atBot atBot ∧ ∀ j, φ H (H j) = j + 1 := by
  rcases k with - | n
  · exact ⟨fun _ h => h, contDiff_snd.contDiffOn, fun H _ => ⟨fun h => by simp, tendsto_id,
      tendsto_id, fun j => j.elim0⟩⟩
  · exact ⟨heightMap, contDiffOn_heightMap, fun H hH => ⟨deriv_heightMap_pos hH,
      (tendsto_heightMap H).1, (tendsto_heightMap H).2, heightMap_apply hH⟩⟩

end Line

/-! ### The thickened surface -/

section Shear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {c : F → ℝ} {φ : ℝ → ℝ}

/-- The change of heights `(x, h) ↦ (x, φ (h + c x))` of the thickened surface. -/
def changeHeight (c : F → ℝ) (φ : ℝ → ℝ) (p : F × ℝ) : F × ℝ :=
  (p.1, φ (p.2 + c p.1))

/-- A shear `(x, h) ↦ (x, h + c x)` preserves the orientation of the thickened surface. -/
theorem preserves_shear (o : Manifold.Orientation I F) (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) :
    (thickenedOrientation o).Preserves (thickenedOrientation o) (changeHeight c id) := by
  intro p
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) c p.1 := hc.mdifferentiableAt (by simp)
  have h : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (changeHeight c id) p _ :=
    (hasMFDerivAt_fst p).prodMk
      ((hasMFDerivAt_snd p).add (hd.hasMFDerivAt.comp p (hasMFDerivAt_fst p)))
  refine ⟨show (E × ℝ) ≃ₗ[ℝ] E × ℝ from (LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ ℝ)
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) c p.1).toLinearMap, fun v => ?_, ?_⟩
  · rw [h.mfderiv]
    rfl
  · exact Manifold.congr_skewProd_refl _ _

/-- A change of heights by an increasing diffeomorphism of the line is an orientation preserving
diffeomorphism of the thickened surface. -/
theorem exists_diffeomorph_changeHeight (o : Manifold.Orientation I F)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ h, 0 < deriv φ h)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) :
    ∃ Θ : (F × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (F × ℝ), ⇑Θ = changeHeight c φ ∧
      (thickenedOrientation o).Preserves (thickenedOrientation o) Θ := by
  have h : ∀ {c' : F → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ c' →
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (changeHeight c' id) := fun hc' =>
    contMDiff_fst.prodMk (contMDiff_snd.add (hc'.comp contMDiff_fst))
  let S : (F × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) :=
    { toFun := changeHeight c id
      invFun := changeHeight (fun x => -c x) id
      left_inv := fun p => by simp [changeHeight]
      right_inv := fun p => by simp [changeHeight]
      contMDiff_toFun := h hc
      contMDiff_invFun := h hc.neg }
  refine ⟨S.trans ((Diffeomorph.refl I F ∞).prodCongr
    (SmoothReparam.diffeomorph φ hφ hd htop hbot)), rfl, ?_⟩
  exact (thickenedOrientation_preserves_prodMap_id o (hφ.differentiable (by simp)) hd).comp
    (preserves_shear o hc)
    ((contMDiff_id.prodMap hφ.contMDiff).mdifferentiable (by simp))
    ((h hc).mdifferentiable (by simp))

end Shear

section Charts

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The heights `H` of the members of a list `β` of charts are **increasing** when later members
with the same chart have greater heights. -/
def IsIncreasing (β : Fin k → Fin r) (H : Fin k → ℝ) : Prop :=
  ∀ e e', e < e' → β e = β e' → H e < H e'

/-- Members of the list with the same chart and the same height are the same. -/
theorem IsIncreasing.eq {β : Fin k → Fin r} {H : Fin k → ℝ} (h : IsIncreasing β H) {e e' : Fin k}
    (hβ : β e = β e') (hH : H e = H e') : e = e' := by
  rcases lt_trichotomy e e' with hlt | rfl | hlt
  · exact absurd hH (h e e' hlt hβ).ne
  · rfl
  · exact absurd hH.symm (h e' e hlt hβ.symm).ne

/-- A smooth function of the surface with the value `i` on the standard segment of the `i`-th
end chart. -/
theorem IsEndCharts.exists_number [T2Space F] [SigmaCompactSpace F] (hκ : IsEndCharts o B κ) :
    ∃ c : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c ∧
      ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i := by
  let K : Fin r → Set F := fun i => (fun y => (κ i).symm (halfPoint 0 y)) '' Icc (-1) 1
  have hmem : ∀ i y, (κ i).symm (halfPoint 0 y) ∈ (κ i).source := fun i y =>
    (κ i).map_target (hκ.target_eq i ▸ mem_univ _)
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.image_of_continuousOn
    ((κ i).continuousOn_symm.comp (continuous_halfPoint.comp (f := fun y : ℝ => ((0 : ℝ), y))
      (by fun_prop)).continuousOn fun y _ => hκ.target_eq i ▸ mem_univ _)
  have hex : ∀ i, ∃ f : C^∞⟮𝓡∂ 2, F; 𝓘(ℝ), ℝ⟯, EqOn f 0 (⋃ j ∈ {j | j ≠ i}, K j) ∧
      EqOn f 1 (K i) := fun i => by
    obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤)
      (s := ⋃ j ∈ {j | j ≠ i}, K j) (t := K i)
      ((Set.toFinite _).isClosed_biUnion fun j _ => (hK j).isClosed) (hK i).isClosed
      (disjoint_iUnion₂_left.2 fun j hj => (hκ.disjoint hj).mono
        (image_subset_iff.2 fun y _ => hmem j y) (image_subset_iff.2 fun y _ => hmem i y))
    exact ⟨f, h0, h1⟩
  choose f h0 h1 using hex
  refine ⟨fun x => ∑ i : Fin r, i * f i x, ?_, fun i y hy => ?_⟩
  · exact contMDiff_finsetSum fun i _ => contMDiff_const.mul (f i).contMDiff
  · have hy' : ∀ i, (κ i).symm (halfPoint 0 y) ∈ K i := fun i => ⟨y, hy, rfl⟩
    beta_reduce
    rw [Finset.sum_eq_single i]
    · rw [h1 i (hy' i), Pi.one_apply, mul_one]
    · exact fun j _ hj => by rw [h0 j (mem_biUnion hj.symm (hy' i)), Pi.zero_apply, mul_zero]
    · simp

/-- A number greater than all differences of the heights `H`. -/
def heightSpread (H : Fin k → ℝ) : ℝ :=
  2 + ∑ e, H e ^ 2

/-- The heights `H` with the ends over later marked points moved above those over earlier ones. -/
def spreadHeights (β : Fin k → Fin r) (H : Fin k → ℝ) (e : Fin k) : ℝ :=
  H e + heightSpread H * (β e : ℕ)

/-- The moved heights are strictly increasing. -/
theorem strictMono_spreadHeights {β : Fin k → Fin r} (hβ : Monotone β) {H : Fin k → ℝ}
    (hH : IsIncreasing β H) : StrictMono (spreadHeights β H) := by
  intro e e' he
  rcases (hβ he.le).eq_or_lt with h | h
  · rw [spreadHeights, spreadHeights, h]
    exact add_lt_add_left (hH e e' he h) _
  · have h1 : ((β e : ℕ) : ℝ) + 1 ≤ (β e' : ℕ) := by exact_mod_cast h
    have h2 : H e ^ 2 + H e' ^ 2 ≤ ∑ e, H e ^ 2 := by
      rw [← Finset.sum_pair (f := fun e => H e ^ 2) he.ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h3 : 0 < heightSpread H :=
      add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : H e - H e' < heightSpread H := by
      rw [heightSpread]
      nlinarith [sq_nonneg (H e - 1), sq_nonneg (H e' + 1)]
    rw [spreadHeights, spreadHeights]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]

/-- **Standard heights.**  The change of heights of the thickened surface which moves the ends of
a link at the heights `H`, one for each member of the list `β` of charts, to the heights
`1, 2, …, k`.  It uses a function `c` of the surface with the value `i` on the standard segment of
the `i`-th end chart. -/
def standardHeights (β : Fin k → Fin r) (c : F → ℝ) (H : Fin k → ℝ) : F × ℝ → F × ℝ :=
  changeHeight (fun x => heightSpread H * c x)
    ((exists_lineHeights k).choose (spreadHeights β H))

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The ends go to the standard heights. -/
theorem standardHeights_apply {β : Fin k → Fin r} (hβ : Monotone β) {c : F → ℝ}
    (hc : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) {H : Fin k → ℝ}
    (hH : IsIncreasing β H) (e : Fin k) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    standardHeights β c H ((κ (β e)).symm (halfPoint 0 y), H e) =
      ((κ (β e)).symm (halfPoint 0 y), (e : ℝ) + 1) := by
  rw [standardHeights, changeHeight, hc _ y hy]
  exact congrArg (Prod.mk _) (((exists_lineHeights k).choose_spec.2 _
    (strictMono_spreadHeights hβ hH)).2.2.2 e)

/-- The change of heights is an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_standardHeights (o : Manifold.Orientation (𝓡∂ 2) F) {β : Fin k → Fin r}
    (hβ : Monotone β) {c : F → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c) {H : Fin k → ℝ}
    (hH : IsIncreasing β H) :
    ∃ Θ : (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ),
      ⇑Θ = standardHeights β c H ∧
        (thickenedOrientation o).Preserves (thickenedOrientation o) Θ := by
  obtain ⟨hs, h⟩ := (exists_lineHeights k).choose_spec
  obtain ⟨hd, htop, hbot, -⟩ := h _ (strictMono_spreadHeights hβ hH)
  refine exists_diffeomorph_changeHeight o (contMDiff_const.mul hc) ?_ hd htop hbot
  rw [← contDiffOn_univ]
  exact hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ =>
    ⟨strictMono_spreadHeights hβ hH, trivial⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The change of heights depends smoothly on the heights. -/
theorem contMDiffOn_standardHeights {β : Fin k → Fin r} (hβ : Monotone β) {c : F → ℝ}
    (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {h : X → Fin k → ℝ} (hh : ∀ e, ContDiffOn ℝ ∞ (fun q => h q e) s)
    (hi : ∀ q ∈ s, IsIncreasing β (h q)) {p : X → F × ℝ}
    (hp : ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ p s) :
    ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q => standardHeights β c (h q) (p q)) s := by
  have hsp : ContDiffOn ℝ ∞ (fun q => heightSpread (h q)) s :=
    contDiffOn_const.add (ContDiffOn.sum fun e _ => (hh e).pow 2)
  have hp1 : ContMDiffOn 𝓘(ℝ, X) (𝓡∂ 2) ∞ (fun q => (p q).1) s :=
    contMDiff_fst.comp_contMDiffOn hp
  have hp2 : ContDiffOn ℝ ∞ (fun q => (p q).2 + heightSpread (h q) * c (p q).1) s :=
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hp)).add
      (hsp.mul (contMDiffOn_iff_contDiffOn.1 (hc.comp_contMDiffOn hp1)))
  refine hp1.prodMk (contMDiffOn_iff_contDiffOn.2 ?_)
  exact (exists_lineHeights k).choose_spec.1.comp ((contDiffOn_pi.2 fun e =>
    (hh e).add (hsp.mul contDiffOn_const)).prodMk hp2) fun q hq =>
    ⟨strictMono_spreadHeights hβ (hi q hq), trivial⟩

end Charts

end MixedLemmas.Skein
