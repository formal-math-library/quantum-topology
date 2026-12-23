/-
Ball families over smaller balls and over products with balls.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Restricting and enlarging the base of a ball family

A ball family restricts to every ball inside its base, scaled back to the unit ball, and pulls
back along the projection of a product of its base with a ball.

## Main definitions

* `StableMappingClass.Recon.ballShift`: the affine map of the unit ball onto a ball in it.
* `StableMappingClass.Recon.BallFamilyData.restrict`: the family over a smaller ball.
* `StableMappingClass.Recon.baseFst`, `StableMappingClass.Recon.baseSnd`: the factors of the base.
* `StableMappingClass.Recon.BallFamilyData.prodBall`: the family over a product with a ball.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

section Opens

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H'] {I : ModelWithCorners ℂ E H}
  {I' : ModelWithCorners ℂ E' H'} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- Differentiability into an open subset is differentiability into the space. -/
theorem mdifferentiableWithinAt_opens_iff {U : Opens M'} {f : M → U} {s : Set M} {x : M} :
    MDifferentiableWithinAt I I' (fun y => (f y : M')) s x ↔
      MDifferentiableWithinAt I I' f s x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

/-- The inclusion of an open subset has surjective differential. -/
theorem surjective_mfderiv_opens_val [IsManifold I' 1 M'] {U : Opens M'} (x : U) :
    Surjective (mfderiv I' I' (Subtype.val : U → M') x) := by
  classical
  set s : M' → U := fun y => if h : y ∈ U then ⟨y, h⟩ else x
  have hs : ∀ y : U, s y = y := fun y => dif_pos y.2
  have heq : (fun y => (s y : M')) =ᶠ[𝓝 (x : M')] id :=
    eventuallyEq_of_mem (U.isOpen.mem_nhds x.2) fun y hy => by
      change ((s y : U) : M') = y
      rw [show s y = ⟨y, hy⟩ from dif_pos hy]
  have hd : MDifferentiableAt I' I' s (x : M') := mdifferentiableWithinAt_univ.1
    (mdifferentiableWithinAt_opens_iff.1 (mdifferentiableWithinAt_univ.2
      (mdifferentiableAt_id.congr_of_eventuallyEq heq)))
  intro v
  have hv : MDifferentiableAt I' I' (Subtype.val : U → M') (s x) :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero _
  have hc := mfderiv_comp (x : M') hv hd
  have he : mfderiv I' I' (fun y => (s y : M')) x = mfderiv I' I' id (x : M') :=
    heq.mfderiv_eq
  rw [show (Subtype.val : U → M') ∘ s = fun y => (s y : M') from rfl, he, mfderiv_id, hs] at hc
  exact ⟨mfderiv I' I' s x v, (DFunLike.congr_fun hc v).symm⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {E₁ E₂ H₁ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℂ E₁ H₁} {I₂ : ModelWithCorners ℂ E₂ H₂} {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- A map is a submersion at a point when its differentials along two maps through the point span
the target. -/
theorem surjective_mfderiv_of_pair {P : M → F} {i : M₁ → M} {j : M₂ → M} {x : M₁} {t : M₂}
    {A : E₁ →L[ℂ] F} {A' : E₂ →L[ℂ] F} (hP : MDifferentiableAt I 𝓘(ℂ, F) P (i x))
    (hi : MDifferentiableAt I₁ I i x) (hj : MDifferentiableAt I₂ I j t) (hjt : j t = i x)
    (h1 : HasMFDerivAt I₁ 𝓘(ℂ, F) (P ∘ i) x A) (h2 : HasMFDerivAt I₂ 𝓘(ℂ, F) (P ∘ j) t A')
    (hs : ∀ v : F, ∃ u w, A u + A' w = v) : Surjective (mfderiv I 𝓘(ℂ, F) P (i x)) := by
  intro v
  obtain ⟨u, w, huw⟩ := hs v
  let T : E →L[ℂ] F := mfderiv I 𝓘(ℂ, F) P (i x)
  let a : E := mfderiv I₁ I i x u
  let b : E := mfderiv I₂ I j t w
  have ha : A u = T a := DFunLike.congr_fun (h1.mfderiv.symm.trans (mfderiv_comp x hP hi)) u
  have hb : A' w = T b := by
    have h := DFunLike.congr_fun
      (h2.mfderiv.symm.trans (mfderiv_comp t (hjt.symm ▸ hP) hj)) w
    rw [hjt] at h
    exact h
  exact ⟨a + b, (T.map_add a b).trans ((congrArg₂ (· + ·) ha hb).symm.trans huw)⟩

end Opens

variable {g n d : ℕ}

/-- The affine map of the unit ball onto the ball of radius `r` round `c`. -/
def ballShift {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    (b : BallBase d) : BallBase d :=
  ⟨c + (r : ℂ) • (b : Fin d → ℂ), hsub (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 b.2))⟩

/-- It is continuous. -/
theorem continuous_ballShift {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) : Continuous (ballShift hr hsub) :=
  (continuous_const.add (continuous_subtype_val.const_smul (r : ℂ))).subtype_mk _

/-- A point of the unit ball goes into the smaller ball. -/
theorem ballShift_mem {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    (b : BallBase d) : (ballShift hr hsub b : Fin d → ℂ) ∈ ball c r := by
  rw [ballShift, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 b.2)

/-- The affine map is injective. -/
theorem ballShift_injective {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) :
    Injective (ballShift hr hsub) := fun _ _ h =>
  Subtype.ext (smul_right_injective _ (Complex.ofReal_ne_zero.2 hr.ne')
    (add_left_cancel (congrArg Subtype.val h)))

namespace BallFamilyData

variable (B : BallFamilyData g n d)

/-- The part of the total space over a ball. -/
def overBall (c : Fin d → ℂ) (r : ℝ) : Opens B.total :=
  ⟨B.proj ⁻¹' ball c r, isOpen_ball.preimage B.continuous_proj⟩

/-- A fibre over the smaller ball lies in that part of the total space. -/
theorem incl_mem_overBall {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    (b : BallBase d) (y : (B.curve (ballShift hr hsub b)).carrier) :
    B.incl (ballShift hr hsub b) y ∈ B.overBall c r := by
  change B.proj _ ∈ ball c r
  rw [B.proj_incl]
  exact ballShift_mem hr hsub b

/-- The fibres in the part over the smaller ball. -/
def restrictIncl {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    (b : BallBase d) (y : (B.curve (ballShift hr hsub b)).carrier) : B.overBall c r :=
  ⟨B.incl (ballShift hr hsub b) y, B.incl_mem_overBall hr hsub b y⟩

open scoped Classical in
/-- The marks over the smaller ball, continued outside by those at the centre. -/
def restrictSect {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) (j : Fin n)
    (b : Fin d → ℂ) : B.overBall c r :=
  if h : b ∈ ball (0 : Fin d → ℂ) 1 then B.restrictIncl hr hsub ⟨b, h⟩ ((B.curve _).mark j)
  else B.restrictIncl hr hsub (ballCentre d) ((B.curve _).mark j)

/-- Over the ball the section is the mark. -/
theorem restrictSect_coe {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    (j : Fin n) (b : BallBase d) :
    B.restrictSect hr hsub j b = B.restrictIncl hr hsub b ((B.curve _).mark j) :=
  dif_pos b.2

/-- The scaled projection. -/
def restrictProj (c : Fin d → ℂ) (r : ℝ) (x : B.overBall c r) : Fin d → ℂ :=
  (r : ℂ)⁻¹ • (B.proj x - c)

/-- A fibre lies over its scaled parameter. -/
theorem restrictProj_restrictIncl {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) (b : BallBase d)
    (y : (B.curve (ballShift hr hsub b)).carrier) :
    B.restrictProj c r (B.restrictIncl hr hsub b y) = b := by
  rw [restrictProj, restrictIncl, B.proj_incl, ballShift, add_sub_cancel_left,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The scaled projection is a submersion. -/
theorem surjective_mfderiv_restrictProj {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (x : B.overBall c r) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (B.restrictProj c r) x) := by
  have hA : HasMFDerivAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun w : Fin d → ℂ => (r : ℂ)⁻¹ • (w - c)) (B.proj x)
      ((r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin d → ℂ)) :=
    (((hasFDerivAt_id (B.proj x)).sub_const c).const_smul ((r : ℂ)⁻¹)).hasMFDerivAt
  have hv : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (Subtype.val : B.overBall c r → B.total) x :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero x
  rw [show B.restrictProj c r = (fun w => (r : ℂ)⁻¹ • (w - c)) ∘ (B.proj ∘ Subtype.val) from rfl,
    (hA.comp x ((B.mdifferentiable_proj _).comp x hv).hasMFDerivAt).mfderiv,
    mfderiv_comp x (B.mdifferentiable_proj _) hv]
  intro v
  obtain ⟨u, hu⟩ := B.surjective_mfderiv (x : B.total) ((r : ℂ) • (v : Fin d → ℂ))
  obtain ⟨w, hw⟩ := surjective_mfderiv_opens_val (I' := 𝓘(ℂ, Fin (d + 1) → ℂ)) x u
  refine ⟨w, ?_⟩
  refine (congrArg (fun z : Fin d → ℂ => (r : ℂ)⁻¹ • z) ((congrArg _ hw).trans hu)).trans ?_
  exact inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hr.ne') (v : Fin d → ℂ)

/-- Compact sets of parameters have compact preimages over the smaller ball. -/
theorem isCompact_preimage_restrictProj {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) :
    IsCompact (B.restrictProj c r ⁻¹' K) := by
  rw [Subtype.isCompact_iff]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hK' : IsCompact ((fun w => c + (r : ℂ) • w) '' K) := hK.image (by fun_prop)
  have hsub' : (fun w => c + (r : ℂ) • w) '' K ⊆ ball c r := by
    rintro _ ⟨w, hw, rfl⟩
    exact ballShift_mem hr hsub ⟨w, hKb hw⟩
  have he : Subtype.val '' (B.restrictProj c r ⁻¹' K) =
      B.proj ⁻¹' ((fun w => c + (r : ℂ) • w) '' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, hx, ?_⟩
      change c + (r : ℂ) • ((r : ℂ)⁻¹ • (B.proj x - c)) = B.proj x
      rw [smul_inv_smul₀ hr0]
      abel
    · rintro ⟨w, hw, hwy⟩
      refine ⟨⟨y, show B.proj y ∈ ball c r from hwy ▸ hsub' ⟨w, hw, rfl⟩⟩, ?_, rfl⟩
      change (r : ℂ)⁻¹ • (B.proj y - c) ∈ K
      rwa [← hwy, add_sub_cancel_left, inv_smul_smul₀ hr0]
  rw [he]
  exact B.isCompact_preimage _ hK' (hsub'.trans hsub)

/-- The sections over the smaller ball are holomorphic. -/
theorem mdifferentiableOn_restrictSect {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) (j : Fin n) :
    MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.restrictSect hr hsub j)
      (ball 0 1) := fun b hb => by
  have he : ∀ w ∈ ball (0 : Fin d → ℂ) 1,
      (B.restrictSect hr hsub j w : B.total) = B.sect j (c + (r : ℂ) • w) := fun w hw => by
    rw [B.restrictSect_coe hr hsub j ⟨w, hw⟩]
    exact (B.isFibre_incl (ballShift hr hsub ⟨w, hw⟩)).2.2.2.2 j
  have hA : MDifferentiableWithinAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun w : Fin d → ℂ => c + (r : ℂ) • w) (ball 0 1) b :=
    ((differentiable_id.const_smul (r : ℂ)).const_add c).mdifferentiable.mdifferentiableOn b hb
  have hs : MDifferentiableWithinAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.sect j)
      (ball 0 1) (c + (r : ℂ) • b) :=
    (B.isSection_sect j).1 _ (ballShift hr hsub ⟨b, hb⟩).2
  have hc : MDifferentiableWithinAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (B.sect j ∘ fun w => c + (r : ℂ) • w) (ball 0 1) b :=
    hs.comp b hA (show ball (0 : Fin d → ℂ) 1 ⊆ (fun w => c + (r : ℂ) • w) ⁻¹' ball 0 1 from
      fun w hw => (ballShift hr hsub ⟨w, hw⟩).2)
  exact (mdifferentiableWithinAt_opens_iff (U := B.overBall c r)).1 (hc.congr he (he b hb))

/-- The fibres are immersed in the part over the smaller ball. -/
theorem isFibre_restrictIncl {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) (b : BallBase d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.restrictIncl hr hsub b) ∧
      Injective (B.restrictIncl hr hsub b) ∧
      (∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.restrictIncl hr hsub b) y)) ∧
      range (B.restrictIncl hr hsub b) = B.restrictProj c r ⁻¹' {(b : Fin d → ℂ)} := by
  obtain ⟨hd, hi, him, hr', -⟩ := B.isFibre_incl (ballShift hr hsub b)
  have hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.restrictIncl hr hsub b) := fun y =>
    mdifferentiableWithinAt_univ.1 (mdifferentiableWithinAt_opens_iff.1
      (mdifferentiableWithinAt_univ.2 (hd y)))
  refine ⟨hd', fun y y' h => hi (congrArg Subtype.val h), fun y => ?_, ?_⟩
  · have hc := mfderiv_comp y
      (contMDiff_subtype_val.mdifferentiable one_ne_zero (B.restrictIncl hr hsub b y)) (hd' y)
    have h := him y
    rw [show B.incl (ballShift hr hsub b) = Subtype.val ∘ B.restrictIncl hr hsub b from rfl,
      hc] at h
    exact Injective.of_comp h
  · refine Subset.antisymm (range_subset_iff.2 fun y => B.restrictProj_restrictIncl hr hsub b y)
      fun x hx => ?_
    obtain ⟨y, hy⟩ := hr'.symm.subset (show (x : B.total) ∈ B.proj ⁻¹'
      {((ballShift hr hsub b : BallBase d) : Fin d → ℂ)} by
        rw [mem_preimage, mem_singleton_iff, ballShift]
        simp only [← mem_singleton_iff.1 hx, restrictProj,
          smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')]
        abel)
    exact ⟨y, Subtype.ext hy⟩

/-- The family over a smaller ball, scaled to the unit ball. -/
def restrict {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) :
    BallFamilyData g n d where
  curve b := B.curve (ballShift hr hsub b)
  nodes_eq b := B.nodes_eq _
  total := B.overBall c r
  proj := B.restrictProj c r
  sect := B.restrictSect hr hsub
  incl := B.restrictIncl hr hsub
  range_proj := by
    rintro _ ⟨x, rfl⟩
    rw [restrictProj, mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr, ← mem_ball_iff_norm]
    exact x.2
  mdifferentiable_proj :=
    (((differentiable_id.sub_const c).fun_const_smul ((r : ℂ)⁻¹)).mdifferentiable).comp
      (B.mdifferentiable_proj.comp (contMDiff_subtype_val.mdifferentiable one_ne_zero))
  surjective_mfderiv := B.surjective_mfderiv_restrictProj hr
  isCompact_preimage _ hK hKb := B.isCompact_preimage_restrictProj hr hsub hK hKb
  isSection_sect j := ⟨B.mdifferentiableOn_restrictSect hr hsub j, fun b hb => by
    rw [B.restrictSect_coe hr hsub j ⟨b, hb⟩, B.restrictProj_restrictIncl]⟩
  isFibre_incl b := by
    obtain ⟨h1, h2, h3, h4⟩ := B.isFibre_restrictIncl hr hsub b
    exact ⟨h1, h2, h3, h4, fun j => (B.restrictSect_coe hr hsub j b).symm⟩

end BallFamilyData

/-- The first factor of a point of the base of a product. -/
def baseFst {k : ℕ} (b : BallBase (d + k)) : BallBase d :=
  ⟨fun i => (b : Fin (d + k) → ℂ) (Fin.castAdd k i), mem_ball_zero_iff.2
    ((pi_norm_lt_iff one_pos).2 fun i =>
      (norm_le_pi_norm _ (Fin.castAdd k i)).trans_lt (mem_ball_zero_iff.1 b.2))⟩

/-- The second factor of a point of the base of a product. -/
def baseSnd {k : ℕ} (b : BallBase (d + k)) : BallBase k :=
  ⟨fun i => (b : Fin (d + k) → ℂ) (Fin.natAdd d i), mem_ball_zero_iff.2
    ((pi_norm_lt_iff one_pos).2 fun i =>
      (norm_le_pi_norm _ (Fin.natAdd d i)).trans_lt (mem_ball_zero_iff.1 b.2))⟩

/-- The factors are continuous. -/
theorem continuous_baseFst {k : ℕ} : Continuous (baseFst (d := d) (k := k)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_apply (Fin.castAdd k i)).comp continuous_subtype_val

/-- The factors are continuous. -/
theorem continuous_baseSnd {k : ℕ} : Continuous (baseSnd (d := d) (k := k)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_apply (Fin.natAdd d i)).comp continuous_subtype_val

/-- Two parameters make one. -/
def appendEquiv (d k : ℕ) : ((Fin d → ℂ) × (Fin k → ℂ)) ≃L[ℂ] (Fin (d + k) → ℂ) :=
  ({ toFun := fun p => Fin.append p.1 p.2
     invFun := fun b => (fun i => b (Fin.castAdd k i), fun i => b (Fin.natAdd d i))
     map_add' := fun p q => funext fun i => by refine Fin.addCases ?_ ?_ i <;> simp
     map_smul' := fun a p => funext fun i => by refine Fin.addCases ?_ ?_ i <;> simp
     left_inv := fun p => by simp
     right_inv := fun b => funext fun i => by refine Fin.addCases ?_ ?_ i <;> simp } :
    ((Fin d → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin (d + k) → ℂ)).toContinuousLinearEquiv

/-- Its value. -/
theorem appendEquiv_apply {k : ℕ} (p : (Fin d → ℂ) × (Fin k → ℂ)) :
    appendEquiv d k p = Fin.append p.1 p.2 :=
  rfl

/-- A joined parameter is in the unit ball exactly when both are. -/
theorem appendEquiv_mem_ball {k : ℕ} {p : (Fin d → ℂ) × (Fin k → ℂ)} :
    appendEquiv d k p ∈ ball (0 : Fin (d + k) → ℂ) 1 ↔
      p.1 ∈ ball (0 : Fin d → ℂ) 1 ∧ p.2 ∈ ball (0 : Fin k → ℂ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff one_pos, appendEquiv_apply]
  refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h i => ?_⟩
  · simpa using h (Fin.castAdd k i)
  · simpa using h (Fin.natAdd d i)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h.1 j
    · simpa using h.2 j

/-- A linear identification of the model of the product. -/
def prodModelEquiv (d k : ℕ) : ((Fin (d + 1) → ℂ) × (Fin k → ℂ)) ≃L[ℂ] (Fin (d + k + 1) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp; omega)

/-- The same, as a change of model space. -/
def prodModelMap (d k : ℕ) :
    OpenPartialHomeomorph (ModelProd (Fin (d + 1) → ℂ) (Fin k → ℂ)) (Fin (d + k + 1) → ℂ) :=
  (prodModelEquiv d k).toHomeomorph.toOpenPartialHomeomorph

/-- It is defined everywhere. -/
theorem mem_prodModelMap_source {k : ℕ} (z : ModelProd (Fin (d + 1) → ℂ) (Fin k → ℂ)) :
    z ∈ (prodModelMap d k).source :=
  mem_univ z

/-- It is analytic both ways. -/
theorem contMDiffOn_prodModelMap (d k : ℕ) :
    ContMDiffOn (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ)) 𝓘(ℂ, Fin (d + k + 1) → ℂ) ω
        (prodModelMap d k) (prodModelMap d k).source ∧
      ContMDiffOn 𝓘(ℂ, Fin (d + k + 1) → ℂ) (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ)) ω
        (prodModelMap d k).symm (prodModelMap d k).target :=
  ⟨Manifold.contMDiffOn_of_model_eq (prodModelMap d k).continuousOn
      (prodModelEquiv d k).contDiff.contDiffOn (subset_univ _) fun _ _ => rfl,
    Manifold.contMDiffOn_of_model_eq (prodModelMap d k).symm.continuousOn
      (prodModelEquiv d k).symm.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl⟩

/-- The unit ball as an open subset. -/
def ballOpens (k : ℕ) : Opens (Fin k → ℂ) :=
  ⟨ball 0 1, isOpen_ball⟩

namespace BallFamilyData

variable (B : BallFamilyData g n d) (k : ℕ)

/-- The total space of the family over the product with a ball. -/
abbrev ProdTotal : Type :=
  Manifold.ModelChange (prodModelMap d k) (B.total × ballOpens k) fun _ =>
    mem_prodModelMap_source _

/-- It is a complex manifold. -/
theorem isManifold_prodTotal :
    IsManifold 𝓘(ℂ, Fin (d + k + 1) → ℂ) ω (B.ProdTotal k) :=
  Manifold.ModelChange.isManifold (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ))
    𝓘(ℂ, Fin (d + k + 1) → ℂ) (contMDiffOn_prodModelMap d k).1 (contMDiffOn_prodModelMap d k).2 _ _

/-- The product as the total space. -/
def toProdTotal : B.total × ballOpens k ≃ B.ProdTotal k :=
  Manifold.ModelChange.equiv _ _ _

/-- The change of model is biholomorphic. -/
theorem contMDiff_toProdTotal :
    ContMDiff (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ)) 𝓘(ℂ, Fin (d + k + 1) → ℂ) ω
        (B.toProdTotal k) ∧
      ContMDiff 𝓘(ℂ, Fin (d + k + 1) → ℂ) (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ)) ω
        (B.toProdTotal k).symm :=
  Manifold.ModelChange.contMDiff_equiv (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ))
    𝓘(ℂ, Fin (d + k + 1) → ℂ) (contMDiffOn_prodModelMap d k).1 (contMDiffOn_prodModelMap d k).2 _ _

/-- The point of the product over a point of the total space and a point of the ball. -/
def prodPoint (x : B.total) (s : BallBase k) : B.ProdTotal k :=
  B.toProdTotal k (x, ⟨s, s.2⟩)

/-- The projection to the product of the bases. -/
def prodProj (x : B.ProdTotal k) : Fin (d + k) → ℂ :=
  appendEquiv d k (B.proj ((B.toProdTotal k).symm x).1,
    (((B.toProdTotal k).symm x).2 : Fin k → ℂ))

/-- The fibres over the product. -/
def prodIncl (b : BallBase (d + k)) (y : (B.curve (baseFst b)).carrier) : B.ProdTotal k :=
  B.prodPoint k (B.incl (baseFst b) y) (baseSnd b)

open scoped Classical in
/-- The marks over the product, continued outside by those at the centre. -/
def prodSect (j : Fin n) (b : Fin (d + k) → ℂ) : B.ProdTotal k :=
  if h : b ∈ ball (0 : Fin (d + k) → ℂ) 1 then B.prodIncl k ⟨b, h⟩ ((B.curve _).mark j)
  else B.prodIncl k (ballCentre (d + k)) ((B.curve _).mark j)

/-- Over the ball the section is the mark. -/
theorem prodSect_coe (j : Fin n) (b : BallBase (d + k)) :
    B.prodSect k j b = B.prodIncl k b ((B.curve _).mark j) :=
  dif_pos b.2

/-- A fibre lies over its parameter. -/
theorem prodProj_prodIncl (b : BallBase (d + k)) (y : (B.curve (baseFst b)).carrier) :
    B.prodProj k (B.prodIncl k b y) = b := by
  change appendEquiv d k (B.proj (B.incl (baseFst b) y), ((baseSnd b : BallBase k) : Fin k → ℂ)) = _
  rw [B.proj_incl]
  exact (appendEquiv d k).apply_symm_apply (b : Fin (d + k) → ℂ)

/-- The projection of the product is holomorphic. -/
theorem mdifferentiable_prodProj :
    MDifferentiable 𝓘(ℂ, Fin (d + k + 1) → ℂ) 𝓘(ℂ, Fin (d + k) → ℂ) (B.prodProj k) := by
  have h1 : MDifferentiable (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ))
      𝓘(ℂ, (Fin d → ℂ) × (Fin k → ℂ))
      (fun p : B.total × ballOpens k => (B.proj p.1, (p.2 : Fin k → ℂ))) :=
    (B.mdifferentiable_proj.comp mdifferentiable_fst).prodMk_space
      ((contMDiff_subtype_val.mdifferentiable one_ne_zero).comp mdifferentiable_snd)
  exact (appendEquiv d k).toContinuousLinearMap.mdifferentiable.comp
    (h1.comp ((B.contMDiff_toProdTotal k).2.mdifferentiable (by simp)))

/-- The copies of the total space in the product are holomorphic. -/
theorem mdifferentiable_prodPoint (s : BallBase k) :
    MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ) (B.prodPoint k · s) :=
  ((B.contMDiff_toProdTotal k).1.mdifferentiable (by simp)).comp
    (mdifferentiable_id.prodMk mdifferentiable_const)

/-- The copies of the ball in the product are holomorphic. -/
theorem mdifferentiable_toProdTotal_right (x : B.total) :
    MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ)
      (fun t : ballOpens k => B.toProdTotal k (x, t)) :=
  ((B.contMDiff_toProdTotal k).1.mdifferentiable (by simp)).comp
    (mdifferentiable_const.prodMk mdifferentiable_id)

/-- The projection of the product is a submersion. -/
theorem surjective_mfderiv_prodProj (p : B.ProdTotal k) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + k + 1) → ℂ) 𝓘(ℂ, Fin (d + k) → ℂ) (B.prodProj k) p) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (B.toProdTotal k).surjective p
  set L : ((Fin d → ℂ) × (Fin k → ℂ)) →L[ℂ] (Fin (d + k) → ℂ) :=
    (appendEquiv d k).toContinuousLinearMap
  have e₁ : B.prodProj k ∘ (B.prodPoint k · ⟨t, t.2⟩) =
      (fun c : Fin d → ℂ => L (c, (t : Fin k → ℂ))) ∘ B.proj := rfl
  have e₂ : (B.prodProj k ∘ fun t : ballOpens k => B.toProdTotal k (x, t)) =
      (fun c : Fin k → ℂ => L (B.proj x, c)) ∘ (Subtype.val : ballOpens k → _) := rfl
  have h1 : HasMFDerivAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + k) → ℂ)
      (B.prodProj k ∘ (B.prodPoint k · ⟨t, t.2⟩)) x
      ((L.comp (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin k → ℂ))).comp
        (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) B.proj x :
          (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ))) := by
    rw [e₁]
    exact (L.hasFDerivAt.comp (B.proj x) (hasFDerivAt_prodMk_left (B.proj x)
      (t : Fin k → ℂ))).hasMFDerivAt.comp x (B.mdifferentiable_proj x).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin (d + k) → ℂ)
      (B.prodProj k ∘ fun t : ballOpens k => B.toProdTotal k (x, t)) t
      ((L.comp (ContinuousLinearMap.inr ℂ (Fin d → ℂ) (Fin k → ℂ))).comp
        (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) (Subtype.val : ballOpens k → _) t :
          (Fin k → ℂ) →L[ℂ] (Fin k → ℂ))) := by
    rw [e₂]
    exact (L.hasFDerivAt.comp (t : Fin k → ℂ) (hasFDerivAt_prodMk_right (B.proj x)
      (t : Fin k → ℂ))).hasMFDerivAt.comp t
        (contMDiff_subtype_val.mdifferentiable one_ne_zero t).hasMFDerivAt
  refine surjective_mfderiv_of_pair (i := (B.prodPoint k · ⟨t, t.2⟩))
    (j := fun t : ballOpens k => B.toProdTotal k (x, t)) (t := t)
    (B.mdifferentiable_prodProj k _) (B.mdifferentiable_prodPoint k _ x)
    (B.mdifferentiable_toProdTotal_right k x t) rfl h1 h2 fun v => ?_
  obtain ⟨u, hu⟩ := B.surjective_mfderiv x (fun i => v (Fin.castAdd k i))
  obtain ⟨w, hw⟩ := surjective_mfderiv_opens_val (I' := 𝓘(ℂ, Fin k → ℂ)) t
    (fun i => v (Fin.natAdd d i))
  refine ⟨u, w, (L.map_add _ _).symm.trans ?_⟩
  exact (congrArg L (Prod.ext ((add_zero _).trans hu) ((zero_add _).trans hw))).trans
    ((appendEquiv d k).apply_symm_apply v)

/-- Compact sets of parameters have compact preimages in the product. -/
theorem isCompact_preimage_prodProj {K : Set (Fin (d + k) → ℂ)} (hK : IsCompact K)
    (hKb : K ⊆ ball 0 1) : IsCompact (B.prodProj k ⁻¹' K) := by
  set e := (appendEquiv d k).symm
  have hK1 : IsCompact ((fun v => (e v).1) '' K) :=
    hK.image (continuous_fst.comp e.continuous)
  have hK2 : IsCompact ((fun v => (e v).2) '' K) :=
    hK.image (continuous_snd.comp e.continuous)
  have hmem : ∀ v ∈ K, (e v).1 ∈ ball (0 : Fin d → ℂ) 1 ∧ (e v).2 ∈ ball (0 : Fin k → ℂ) 1 :=
    fun v hv => appendEquiv_mem_ball.1 (by
      rw [(appendEquiv d k).apply_symm_apply]
      exact hKb hv)
  have hc : IsCompact ((Subtype.val : ballOpens k → _) ⁻¹' ((fun v => (e v).2) '' K)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hK2
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨_, (hmem v hv).2⟩, rfl⟩
  refine (((B.isCompact_preimage _ hK1 (image_subset_iff.2 fun v hv => (hmem v hv).1)).prod
    hc).image (B.contMDiff_toProdTotal k).1.continuous).of_isClosed_subset
      (hK.isClosed.preimage (B.mdifferentiable_prodProj k).continuous) fun p hp => ?_
  refine ⟨(B.toProdTotal k).symm p, ⟨⟨_, hp, ?_⟩, ⟨_, hp, ?_⟩⟩, Equiv.apply_symm_apply _ _⟩
  · exact congrArg Prod.fst (e.apply_symm_apply _ |>.trans rfl :
      e (appendEquiv d k _) = (B.proj ((B.toProdTotal k).symm p).1, _))
  · exact congrArg Prod.snd (e.apply_symm_apply _ |>.trans rfl :
      e (appendEquiv d k _) = (_, (((B.toProdTotal k).symm p).2 : Fin k → ℂ)))

/-- The sections over the product are holomorphic. -/
theorem mdifferentiableOn_prodSect (j : Fin n) :
    MDifferentiableOn 𝓘(ℂ, Fin (d + k) → ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ) (B.prodSect k j)
      (ball 0 1) := by
  intro b hb
  set e := (appendEquiv d k).symm.toContinuousLinearMap
  have hf : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + k) → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun v => (e v).1) (ball 0 1) b :=
    ((ContinuousLinearMap.fst ℂ _ _).comp e).mdifferentiable.mdifferentiableOn b hb
  have hs : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + k) → ℂ) 𝓘(ℂ, Fin k → ℂ)
      (fun v => (e v).2) (ball 0 1) b :=
    ((ContinuousLinearMap.snd ℂ _ _).comp e).mdifferentiable.mdifferentiableOn b hb
  classical
  set t : (Fin (d + k) → ℂ) → ballOpens k := fun v =>
    if h : (e v).2 ∈ ball (0 : Fin k → ℂ) 1 then ⟨_, h⟩ else ⟨0, mem_ball_self one_pos⟩
  have ht : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + k) → ℂ) 𝓘(ℂ, Fin k → ℂ) t (ball 0 1) b :=
    mdifferentiableWithinAt_opens_iff.1 (hs.congr
      (fun v hv => congrArg Subtype.val (dif_pos (baseSnd ⟨v, hv⟩).2))
      (congrArg Subtype.val (dif_pos (baseSnd ⟨b, hb⟩).2)))
  have hσ : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + k) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (fun v => B.sect j (e v).1) (ball 0 1) b :=
    ((B.isSection_sect j).1 _ (baseFst ⟨b, hb⟩).2).comp b hf
      (show ball (0 : Fin (d + k) → ℂ) 1 ⊆ (fun v => (e v).1) ⁻¹' ball 0 1 from
        fun v hv => (baseFst ⟨v, hv⟩).2)
  have key : ∀ v : BallBase (d + k),
      B.prodSect k j v = B.toProdTotal k (B.sect j (e v).1, t v) := fun v =>
    (B.prodSect_coe k j v).trans (congrArg (B.toProdTotal k)
      (Prod.ext ((B.isFibre_incl _).2.2.2.2 j) (dif_pos (baseSnd v).2).symm))
  exact (((B.contMDiff_toProdTotal k).1.mdifferentiable (by simp) _).comp_mdifferentiableWithinAt
    b (hσ.prodMk ht)).congr (fun v hv => key ⟨v, hv⟩) (key ⟨b, hb⟩)

/-- The fibres over the product are immersed. -/
theorem isFibre_prodIncl (b : BallBase (d + k)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ) (B.prodIncl k b) ∧
      Injective (B.prodIncl k b) ∧
      (∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ) (B.prodIncl k b) y)) ∧
      range (B.prodIncl k b) = B.prodProj k ⁻¹' {(b : Fin (d + k) → ℂ)} := by
  obtain ⟨hd, hi, him, hr, -⟩ := B.isFibre_incl (baseFst b)
  have hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ) (B.prodIncl k b) :=
    (B.mdifferentiable_prodPoint k (baseSnd b)).comp hd
  refine ⟨hd', fun y y' h => hi (congrArg Prod.fst ((B.toProdTotal k).injective h)),
    fun y => ?_, ?_⟩
  · have hs : MDifferentiableAt 𝓘(ℂ, Fin (d + k + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (fun p => ((B.toProdTotal k).symm p).1) (B.prodIncl k b y) :=
      (mdifferentiable_fst.comp ((B.contMDiff_toProdTotal k).2.mdifferentiable (by simp))) _
    have hc := mfderiv_comp y hs (hd' y)
    have h := him y
    rw [show B.incl (baseFst b) = (fun p => ((B.toProdTotal k).symm p).1) ∘ B.prodIncl k b from rfl,
      hc] at h
    exact Injective.of_comp h
  · refine Subset.antisymm (range_subset_iff.2 fun y => B.prodProj_prodIncl k b y) fun p hp => ?_
    have he : (B.proj ((B.toProdTotal k).symm p).1, (((B.toProdTotal k).symm p).2 : Fin k → ℂ)) =
        (appendEquiv d k).symm (b : Fin (d + k) → ℂ) := by
      rw [← show B.prodProj k p = _ from hp]
      exact ((appendEquiv d k).symm_apply_apply _).symm
    obtain ⟨y, hy⟩ := hr.symm.subset (show ((B.toProdTotal k).symm p).1 ∈
      B.proj ⁻¹' {((baseFst b : BallBase d) : Fin d → ℂ)} from congrArg Prod.fst he)
    exact ⟨y, (congrArg (B.toProdTotal k) (Prod.ext hy
      (Subtype.ext (congrArg Prod.snd he).symm))).trans (Equiv.apply_symm_apply _ _)⟩

/-- The family pulled back along the projection of a product of the base with a ball. -/
def prodBall : BallFamilyData g n (d + k) where
  curve b := B.curve (baseFst b)
  nodes_eq b := B.nodes_eq _
  total := B.ProdTotal k
  isManifold := B.isManifold_prodTotal k
  proj := B.prodProj k
  sect := B.prodSect k
  incl := B.prodIncl k
  range_proj := by
    rintro _ ⟨x, rfl⟩
    exact appendEquiv_mem_ball.2 ⟨B.range_proj (mem_range_self _), ((B.toProdTotal k).symm x).2.2⟩
  mdifferentiable_proj := B.mdifferentiable_prodProj k
  surjective_mfderiv := B.surjective_mfderiv_prodProj k
  isCompact_preimage _ hK hKb := B.isCompact_preimage_prodProj k hK hKb
  isSection_sect j := ⟨B.mdifferentiableOn_prodSect k j, fun b hb => by
    rw [B.prodSect_coe k j ⟨b, hb⟩, B.prodProj_prodIncl]⟩
  isFibre_incl b := by
    obtain ⟨h1, h2, h3, h4⟩ := B.isFibre_prodIncl k b
    exact ⟨h1, h2, h3, h4, fun j => (B.prodSect_coe k j b).symm⟩

end BallFamilyData

end StableMappingClass.Recon
