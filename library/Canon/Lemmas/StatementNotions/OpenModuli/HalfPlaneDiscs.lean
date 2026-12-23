/-
Discs with open boundaries, cut out of the half-plane.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Polar
import Canon.Lemmas.StatementNotions.OpenModuli.FreeSurface

/-!
# Discs with open boundaries

Half-discs taken out of a large half-disc leave a disc with one incoming boundary for each of them
and one outgoing boundary.

## Main definitions

* `StatementNotions.OpenModuli.HalfDiscs`: half-discs in a large one.
* `StatementNotions.OpenModuli.HalfDiscs.family`: the disc with open boundaries.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The point `p` of the real line. -/
def realPoint (p : ℝ) : Plane := !₂[0, p]

/-- The map `x ↦ p + r x` of the half-plane. -/
def affineMap (p r : ℝ) (hr : 0 ≤ r) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨realPoint p + r • x.1, by
    have h : (realPoint p + r • x.1) 0 = r * x.1 0 := by simp [realPoint]
    rw [h]
    exact mul_nonneg hr x.2⟩

theorem contMDiff_affineMap (p r : ℝ) (hr : 0 ≤ r) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (affineMap p r hr) := by
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ ((𝓡∂ 2) ∘ affineMap p r hr) :=
    ((contDiff_const (c := realPoint p)).add (contDiff_id.const_smul r)).contMDiff.comp
      (𝓡∂ 2).contMDiff
  exact ((𝓡∂ 2).contMDiffOn_symm.comp_contMDiff h fun x => mem_range_self _).congr
    fun x => ((𝓡∂ 2).left_inv _).symm

theorem affineMap_affineMap {p q r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : EuclideanHalfSpace 2) :
    affineMap p r hr (affineMap q s hs x) = affineMap (p + r * q) (r * s) (mul_nonneg hr hs) x := by
  refine Subtype.ext ?_
  show realPoint p + r • (realPoint q + s • x.1) = realPoint (p + r * q) + (r * s) • x.1
  ext i
  fin_cases i <;> simp [realPoint] <;> ring

theorem affineMap_zero_one (x : EuclideanHalfSpace 2) : affineMap 0 1 zero_le_one x = x := by
  refine Subtype.ext ?_
  show realPoint 0 + (1 : ℝ) • x.1 = x.1
  ext i
  fin_cases i <;> simp [realPoint]

/-- The diffeomorphism `x ↦ p + r x` of the half-plane, for positive `r`. -/
def affineDiffeo (p r : ℝ) (hr : 0 < r) :
    EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 where
  toFun := affineMap p r hr.le
  invFun := affineMap (-(r⁻¹ * p)) r⁻¹ (inv_nonneg.2 hr.le)
  left_inv x := by
    simp only [affineMap_affineMap]
    convert affineMap_zero_one x using 2
    · ring
    · exact inv_mul_cancel₀ hr.ne'
  right_inv x := by
    simp only [affineMap_affineMap]
    convert affineMap_zero_one x using 2
    · field_simp
      ring
    · exact mul_inv_cancel₀ hr.ne'
  contMDiff_toFun := contMDiff_affineMap p r hr.le
  contMDiff_invFun := contMDiff_affineMap _ _ (inv_nonneg.2 hr.le)

theorem mfderiv_affineMap (p r : ℝ) (hr : 0 ≤ r) (x : EuclideanHalfSpace 2) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (affineMap p r hr) x v = r • v := by
  have h : fderivWithin ℝ ((𝓡∂ 2) ∘ affineMap p r hr ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) x.1 =
      r • ContinuousLinearMap.id ℝ Plane := by
    refine HasFDerivWithinAt.fderivWithin (HasFDerivWithinAt.congr
      (f := fun v => realPoint p + r • v)
      ((((hasFDerivAt_id x.1).const_smul r).const_add _).hasFDerivWithinAt) ?_ ?_)
      ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self x))
    · rintro _ ⟨y, rfl⟩
      exact congrArg (fun y => realPoint p + r • y.1) ((𝓡∂ 2).left_inv y)
    · exact congrArg (fun y => realPoint p + r • y.1) ((𝓡∂ 2).left_inv x)
  rw [((contMDiff_affineMap p r hr).mdifferentiable (by simp) x).mfderiv]
  exact DFunLike.congr_fun h v

/-- An affine map between open parts of the half-plane. -/
theorem mfderiv_of_coe_eq_affineMap {U V : Opens (EuclideanHalfSpace 2)} {f : U → V} {p r : ℝ}
    {hr : 0 ≤ r} (hf : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) f)
    (h : ∀ z, (f z).1 = affineMap p r hr z.1) (z : U) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) f z v = r • v := by
  have hV : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → EuclideanHalfSpace 2) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have hU : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have h1 := mfderiv_comp z (hV _) (hf z)
  rw [mfderiv_opens_subtype_val,
    show Subtype.val ∘ f = affineMap p r hr ∘ Subtype.val from funext h,
    mfderiv_comp z ((contMDiff_affineMap p r hr).mdifferentiable (by simp) _) (hU z),
    mfderiv_opens_subtype_val] at h1
  exact (DFunLike.congr_fun h1 v).symm.trans (mfderiv_affineMap p r hr z.1 v)

/-- A local diffeomorphism that is injective is a constant family of open embeddings. -/
theorem isEmbeddingFamily_const {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] {f : M → N} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (h : Function.Injective f) (n : ℕ) : IsEmbeddingFamily fun _ : ExtendedSimplex n => f :=
  ⟨fun _ => h, (Diffeomorph.refl (𝓡 n) (ExtendedSimplex n) ∞).isLocalDiffeomorph.prodMap hf⟩

/-- Affine maps between open parts of the half-plane are local diffeomorphisms. -/
theorem isLocalDiffeomorph_of_coe_eq_affineMap {U V : Opens (EuclideanHalfSpace 2)} {f : V → U}
    {p r : ℝ} (hr : 0 < r) (h : ∀ z, (f z).1 = affineMap p r hr.le z.1) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f := by
  have hU : ∀ z : V, affineDiffeo p r hr z.1 ∈ U := fun z => by
    have h' := (f z).2
    rwa [h z] at h'
  rw [show f = fun z => ⟨affineDiffeo p r hr z.1, hU z⟩ from funext fun z => Subtype.ext (h z)]
  exact isLocalDiffeomorph_codRestrict_opens (fun z => IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorph_subtype_val V z) ((affineDiffeo p r hr).isLocalDiffeomorph z.1)) U hU

/-- Affine maps between open parts of the half-plane are open embeddings. -/
theorem isEmbeddingFamily_of_coe_eq_affineMap {U V : Opens (EuclideanHalfSpace 2)} {f : V → U}
    {p r : ℝ} (hr : 0 < r) (h : ∀ z, (f z).1 = affineMap p r hr.le z.1) (n : ℕ) :
    IsEmbeddingFamily fun _ : ExtendedSimplex n => f :=
  isEmbeddingFamily_const (isLocalDiffeomorph_of_coe_eq_affineMap hr h)
    (fun z w hzw => Subtype.ext ((affineDiffeo p r hr).injective
      ((h z).symm.trans ((congrArg Subtype.val hzw).trans (h w))))) n

/-- Affine maps between open parts of the half-plane are holomorphic. -/
theorem mfderiv_planeI_of_coe_eq_affineMap {U V : Opens (EuclideanHalfSpace 2)} {f : V → U}
    {p r : ℝ} (hr : 0 < r) (h : ∀ z, (f z).1 = affineMap p r hr.le z.1) (z : V) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) f z (planeI v) =
      planeI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) f z v) := by
  have hd := (isLocalDiffeomorph_of_coe_eq_affineMap hr h).contMDiff.mdifferentiable (by simp)
  rw [mfderiv_of_coe_eq_affineMap hd h, mfderiv_of_coe_eq_affineMap hd h]
  exact (planeI.map_smul r v).symm

/-- Affine maps of the half-annulus into an open part of the half-plane are collars. -/
theorem isCollar_of_coe_eq_affineMap {U : Opens (EuclideanHalfSpace 2)} {f : halfAnnulus → U}
    {p r : ℝ} (hr : 0 < r) (h : ∀ z, (f z).1 = affineMap p r hr.le z.1) (n : ℕ)
    (E : Set halfAnnulus) :
    IsCollar (n := n) (fun _ (x : U) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => f)
      E :=
  ⟨isEmbeddingFamily_of_coe_eq_affineMap hr h n,
    fun _ => mfderiv_planeI_of_coe_eq_affineMap hr h, fun _ _ _ _ => rfl⟩

/-- Half-discs of radius `size i` about the points `point i` of the real line, from left to right
and far from each other, inside the half-disc of radius `outer` about `0`. -/
structure HalfDiscs (k : ℕ) where
  /-- The centres. -/
  point : Fin k → ℝ
  /-- The radii. -/
  size : Fin k → ℝ
  /-- The radius of the large half-disc. -/
  outer : ℝ
  size_pos : ∀ i, 0 < size i
  outer_pos : 0 < outer
  abs_add_le : ∀ i, |point i| + size i ≤ outer
  add_le : ∀ i j, i < j → point i + 8 * size i + 8 * size j ≤ point j

namespace HalfDiscs

variable {k : ℕ} (D : HalfDiscs k)

theorem norm_realPoint (p : ℝ) : ‖realPoint p‖ = |p| := by
  simp [realPoint, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem realPoint_sub (p q : ℝ) : realPoint p - realPoint q = realPoint (p - q) := by
  ext i
  fin_cases i <;> simp [realPoint]

/-- The part of the half-plane inside the half-disc of radius `8 * outer` and outside the small
half-discs. -/
def region : Opens (EuclideanHalfSpace 2) where
  carrier := {x | ‖x.1‖ < 8 * D.outer ∧ ∀ i, D.size i < ‖x.1 - realPoint (D.point i)‖}
  is_open' := by
    have h : {x : EuclideanHalfSpace 2 | ‖x.1‖ < 8 * D.outer ∧
        ∀ i, D.size i < ‖x.1 - realPoint (D.point i)‖} =
        {x | ‖x.1‖ < 8 * D.outer} ∩ ⋂ i, {x | D.size i < ‖x.1 - realPoint (D.point i)‖} := by
      ext
      simp
    rw [h]
    exact (isOpen_lt continuous_subtype_val.norm continuous_const).inter <|
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (f := fun _ : EuclideanHalfSpace 2 => D.size i)
        (continuous_subtype_val.sub continuous_const).norm

theorem le_abs_sub {i j : Fin k} (h : i ≠ j) :
    8 * D.size i + 8 * D.size j ≤ |D.point i - D.point j| := by
  rcases h.lt_or_gt with h | h
  · rw [abs_sub_comm]
    linarith [D.add_le i j h, le_abs_self (D.point j - D.point i)]
  · linarith [D.add_le j i h, le_abs_self (D.point i - D.point j)]

theorem norm_affineMap_sub (p r : ℝ) (hr : 0 ≤ r) (x : EuclideanHalfSpace 2) :
    ‖(affineMap p r hr x).1 - realPoint p‖ = r * ‖x.1‖ := by
  show ‖realPoint p + r • x.1 - realPoint p‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]

theorem incoming_mem (i : Fin k) (z : halfAnnulus) :
    affineMap (D.point i) (D.size i) (D.size_pos i).le z.1 ∈ D.region := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  have h8 : ‖z.1.1‖ < 8 := z.2.2
  have hs := D.size_pos i
  have hz := norm_affineMap_sub (D.point i) (D.size i) hs.le z.1
  refine ⟨?_, fun j => ?_⟩
  · have h := norm_le_norm_add_norm_sub' (affineMap (D.point i) (D.size i) hs.le z.1).1
      (realPoint (D.point i))
    rw [hz, norm_realPoint] at h
    nlinarith [D.abs_add_le i, abs_nonneg (D.point i)]
  · rcases eq_or_ne i j with rfl | hij
    · rw [hz]
      nlinarith
    · have h := norm_sub_le_norm_sub_add_norm_sub (realPoint (D.point i))
        (affineMap (D.point i) (D.size i) hs.le z.1).1 (realPoint (D.point j))
      rw [realPoint_sub, norm_realPoint, norm_sub_rev, hz] at h
      nlinarith [D.le_abs_sub hij, D.size_pos j]

theorem outgoing_mem (z : halfAnnulus) : affineMap 0 D.outer D.outer_pos.le z.1 ∈ D.region := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  have h8 : ‖z.1.1‖ < 8 := z.2.2
  have hs := D.outer_pos
  have hz := norm_affineMap_sub 0 D.outer hs.le z.1
  rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero] at hz
  refine ⟨?_, fun j => ?_⟩
  · rw [hz]
    nlinarith
  · have h := norm_le_norm_add_norm_sub (realPoint (D.point j))
      (affineMap 0 D.outer hs.le z.1).1
    rw [hz, norm_realPoint, norm_sub_rev] at h
    nlinarith [D.abs_add_le j]

/-- The collar of an incoming boundary. -/
def incoming (i : Fin k) (z : halfAnnulus) : D.region := ⟨_, D.incoming_mem i z⟩

/-- The collar of the outgoing boundary. -/
def outgoing (z : halfAnnulus) : D.region := ⟨_, D.outgoing_mem z⟩

theorem point_lt {i j : Fin k} (h : i < j) : D.point i < D.point j := by
  linarith [D.add_le i j h, D.size_pos i, D.size_pos j]

/-- The number of half-discs to the left of the point `t`. -/
def count (t : ℝ) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun i => D.point i < t).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem coe_count (t : ℝ) :
    (D.count t : ℕ) = (Finset.univ.filter fun i => D.point i < t).card := rfl

theorem count_of_lt {i : Fin k} {t : ℝ} (h : t < D.point i)
    (h' : D.point i - 8 * D.size i < t) : D.count t = i.castSucc := by
  refine Fin.ext ?_
  rw [coe_count, Fin.val_castSucc, ← Fin.card_Iio i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  refine ⟨fun hj => lt_of_not_ge fun hij => ?_, fun hj => ?_⟩
  · rcases hij.lt_or_eq with hij | rfl
    · linarith [D.point_lt hij]
    · linarith
  · linarith [D.add_le j i hj, D.size_pos j]

theorem count_of_gt {i : Fin k} {t : ℝ} (h : D.point i < t)
    (h' : t < D.point i + 8 * D.size i) : D.count t = i.succ := by
  refine Fin.ext ?_
  rw [coe_count, Fin.val_succ, ← Fin.card_Iic i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  refine ⟨fun hj => le_of_not_gt fun hij => ?_, fun hj => ?_⟩
  · linarith [D.add_le i j hij, D.size_pos j]
  · rcases hj.lt_or_eq with hj | rfl
    · linarith [D.point_lt hj]
    · exact h

theorem count_of_le {t : ℝ} (h : ∀ i, t ≤ D.point i) : D.count t = 0 :=
  Fin.ext <| by
    rw [coe_count, Finset.filter_false_of_mem fun i _ => (h i).not_gt, Finset.card_empty]
    rfl

theorem count_of_forall_lt {t : ℝ} (h : ∀ i, D.point i < t) : D.count t = Fin.last k :=
  Fin.ext <| by
    rw [coe_count, Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ, Fintype.card_fin,
      Fin.val_last]

theorem mem_boundary_iff {U : Opens (EuclideanHalfSpace 2)} {x : U} :
    x ∈ (𝓡∂ 2).boundary U ↔ x.1.1 0 = 0 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]

theorem eq_realPoint {U : Opens (EuclideanHalfSpace 2)} {x : U} (hx : x ∈ (𝓡∂ 2).boundary U) :
    x.1.1 = realPoint (x.1.1 1) := by
  have h := mem_boundary_iff.1 hx
  ext i
  fin_cases i
  · exact h
  · rfl

theorem isLocallyConstant_count :
    IsLocallyConstant fun x : (𝓡∂ 2).boundary D.region => D.count (x.1.1.1 1) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hc : Continuous fun x : (𝓡∂ 2).boundary D.region => x.1.1.1 1 := by fun_prop
  have h : ∀ i, ∀ᶠ y : (𝓡∂ 2).boundary D.region in 𝓝 x,
      D.point i < y.1.1.1 1 ↔ D.point i < x.1.1.1 1 := fun i => by
    have hi : D.size i < |x.1.1.1 1 - D.point i| := by
      have h := x.1.2.2 i
      rwa [eq_realPoint x.2, realPoint_sub, norm_realPoint] at h
    rcases lt_trichotomy (x.1.1.1 1) (D.point i) with h | h | h
    · exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy => by
        simp only [h.not_gt, hy.not_gt]
    · rw [h, sub_self, abs_zero] at hi
      exact absurd hi (D.size_pos i).not_gt
    · exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => by simp only [h, hy]
  filter_upwards [eventually_all.2 h] with y hy
  exact Fin.ext (by rw [coe_count, coe_count, Finset.filter_congr fun i _ => hy i])

/-- A map runs out of a space along a function that does not take the limit value there. -/
theorem tendsto_cocompact_of_comp {X Y : Type*} [TopologicalSpace X] {f : Y → X} {F : X → ℝ}
    {ρ : Y → ℝ} {c : ℝ} (s : Set ℝ) (hF : Continuous F) (hc : ∀ x, F x ≠ c)
    (h : ∀ y, F (f y) = ρ y) : Tendsto f (comap ρ (𝓝[s] c)) (cocompact X) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  have hm : (F '' K)ᶜ ∈ 𝓝 c :=
    (hK.image hF).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hc x hx
  filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds hm)] with y hy hyK
  exact hy ⟨f y, hyK, h y⟩

theorem norm_incoming (i : Fin k) (z : halfAnnulus) :
    ‖(D.incoming i z).1.1 - realPoint (D.point i)‖ = D.size i * radius z :=
  norm_affineMap_sub _ _ (D.size_pos i).le _

theorem norm_outgoing (z : halfAnnulus) : ‖(D.outgoing z).1.1‖ = D.outer * radius z := by
  have h := norm_affineMap_sub 0 D.outer D.outer_pos.le z.1
  rwa [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero] at h

theorem nonempty_freeBoundary_of_lt {x : D.region} (hx : D.outer < ‖x.1.1‖) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary D.region).Nonempty := by
  have hr : 0 < ‖x.1.1‖ := D.outer_pos.trans hx
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖HalfPlanePolar.point (s, ‖x.1.1‖)‖ = ‖x.1.1‖ := fun s hs =>
    congrArg Prod.snd (HalfPlanePolar.polar_point hs hr)
  have hm : ∀ s : Icc (0 : ℝ) 1, 0 ≤ HalfPlanePolar.point (s, ‖x.1.1‖) 0 := fun s => by
    refine mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by have := s.2.1; positivity) ?_)
    exact mul_le_of_le_one_right Real.pi_pos.le s.2.2
  let γ : Icc (0 : ℝ) 1 → D.region := fun s => ⟨⟨HalfPlanePolar.point (s, ‖x.1.1‖), hm s⟩, by
    refine ⟨(hn s s.2).trans_lt x.2.1, fun j => ?_⟩
    have h := norm_le_norm_add_norm_sub (realPoint (D.point j)) (HalfPlanePolar.point (s, ‖x.1.1‖))
    rw [hn s s.2, norm_realPoint, norm_sub_rev] at h
    show D.size j < ‖HalfPlanePolar.point (s, ‖x.1.1‖) - _‖
    linarith [D.abs_add_le j]⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact HalfPlanePolar.contDiff_point.continuous.comp (by fun_prop)
  have hx' : γ ⟨_, HalfPlanePolar.polar_fst_mem x.1.2⟩ = x :=
    Subtype.ext (Subtype.ext (HalfPlanePolar.point_polar x.1.1))
  refine ⟨γ ⟨0, by simp⟩, (isPreconnected_range hγ).subset_connectedComponent ⟨_, hx'⟩ ⟨_, rfl⟩,
    mem_boundary_iff.2 ?_⟩
  show ‖x.1.1‖ * Real.sin (Real.pi * 0) = 0
  simp

theorem nonempty_freeBoundary (x : D.region) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary D.region).Nonempty := by
  rcases lt_or_ge D.outer ‖x.1.1‖ with hx | hx
  · exact D.nonempty_freeBoundary_of_lt hx
  have ho := D.outer_pos
  have h0 : ∀ t : ℝ, (x.1.1 + t • (!₂[1, 0] : Plane)) 0 = x.1.1 0 + t := fun t => by simp
  have h1 : ∀ t : ℝ, (x.1.1 + t • (!₂[1, 0] : Plane)) 1 = x.1.1 1 := fun t => by simp
  have hx0 : 0 ≤ x.1.1 0 := x.1.2
  let γ : Icc (0 : ℝ) (2 * D.outer) → D.region := fun t =>
    ⟨⟨x.1.1 + t.1 • !₂[1, 0], by rw [h0]; exact add_nonneg hx0 t.2.1⟩, by
      refine ⟨?_, fun j => (x.2.2 j).trans_le ?_⟩
      · have he : ‖(!₂[1, 0] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq]
        have h := norm_add_le x.1.1 (t.1 • (!₂[1, 0] : Plane))
        rw [norm_smul, he, Real.norm_of_nonneg t.2.1] at h
        show ‖x.1.1 + t.1 • (!₂[1, 0] : Plane)‖ < _
        linarith [t.2.2]
      · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Fin.sum_univ_two, PiLp.sub_apply, h0, h1, Real.norm_eq_abs, sq_abs]
        have hp : realPoint (D.point j) 0 = 0 := by simp [realPoint]
        rw [hp]
        nlinarith [t.2.1]⟩
  have hγ : Continuous γ := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
  have hx' : γ ⟨0, by simp [ho.le]⟩ = x := Subtype.ext (Subtype.ext (by simp [γ]))
  have : PreconnectedSpace (Icc (0 : ℝ) (2 * D.outer)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hm : γ ⟨2 * D.outer, by simp [ho.le]⟩ ∈ connectedComponent x :=
    (isPreconnected_range hγ).subset_connectedComponent ⟨_, hx'⟩ ⟨_, rfl⟩
  rw [connectedComponent_eq hm]
  refine D.nonempty_freeBoundary_of_lt ?_
  have h := PiLp.norm_apply_le (x.1.1 + (2 * D.outer) • (!₂[1, 0] : Plane)) 0
  rw [h0, Real.norm_of_nonneg (by positivity)] at h
  show D.outer < ‖x.1.1 + (2 * D.outer) • (!₂[1, 0] : Plane)‖
  linarith

theorem continuous_norm_sub (p : ℝ) :
    Continuous fun x : D.region => ‖x.1.1 - realPoint p‖ :=
  ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).norm

theorem tendsto_incoming (i : Fin k) :
    Tendsto (D.incoming i) (comap radius (𝓝[>] 1)) (cocompact D.region) := by
  have hF : Continuous fun x : D.region => (D.size i)⁻¹ * ‖x.1.1 - realPoint (D.point i)‖ :=
    (D.continuous_norm_sub (D.point i)).const_mul _
  refine tendsto_cocompact_of_comp _ hF (fun x hx => ?_) fun z => ?_
  · exact (x.2.2 i).ne ((inv_mul_eq_one₀ (D.size_pos i).ne').1 hx)
  · show (D.size i)⁻¹ * ‖(D.incoming i z).1.1 - realPoint (D.point i)‖ = radius z
    rw [D.norm_incoming, inv_mul_cancel_left₀ (D.size_pos i).ne']

theorem tendsto_outgoing : Tendsto D.outgoing (comap radius (𝓝[<] 8)) (cocompact D.region) := by
  have hF : Continuous fun x : D.region => D.outer⁻¹ * ‖x.1.1‖ :=
    (continuous_subtype_val.comp continuous_subtype_val).norm.const_mul _
  refine tendsto_cocompact_of_comp _ hF (fun x hx => ?_) fun z => ?_
  · exact x.2.1.ne (by rwa [inv_mul_eq_iff_eq_mul₀ D.outer_pos.ne', mul_comm] at hx)
  · show D.outer⁻¹ * ‖(D.outgoing z).1.1‖ = radius z
    rw [D.norm_outgoing, inv_mul_cancel_left₀ D.outer_pos.ne']

theorem incoming_ne {i j : Fin k} (h : i ≠ j) (z w : halfAnnulus) :
    D.incoming i z ≠ D.incoming j w := fun e => by
  have h1 := D.norm_incoming i z
  have h2 := D.norm_incoming j w
  have h3 := norm_sub_le_norm_sub_add_norm_sub (realPoint (D.point i)) (D.incoming i z).1.1
    (realPoint (D.point j))
  rw [realPoint_sub, norm_realPoint, norm_sub_rev, h1, e, h2] at h3
  have hz : radius z < 8 := z.2.2
  have hw : radius w < 8 := w.2.2
  nlinarith [D.le_abs_sub h, D.size_pos i, D.size_pos j]

theorem radius_le_radius {i : Fin k} {z w : halfAnnulus} (h : D.incoming i z = D.outgoing w) :
    radius w ≤ radius z := by
  have h1 := D.norm_incoming i z
  have h2 := norm_le_norm_add_norm_sub' (D.incoming i z).1.1 (realPoint (D.point i))
  rw [h1, norm_realPoint, h, D.norm_outgoing] at h2
  have hz : 1 < radius z := z.2.1
  have h3 := mul_le_mul_of_nonneg_right (D.abs_add_le i) (zero_le_one.trans hz.le)
  exact le_of_mul_le_mul_left (by nlinarith [abs_nonneg (D.point i)]) D.outer_pos

theorem exists_eq_affineMap {p r : ℝ} (hr : 0 < r) {x : EuclideanHalfSpace 2}
    (h : r < ‖x.1 - realPoint p‖) (h' : ‖x.1 - realPoint p‖ < 8 * r) :
    ∃ z : halfAnnulus, affineMap p r hr.le z.1 = x := by
  have hx : affineMap p r hr.le ((affineDiffeo p r hr).symm x) = x :=
    (affineDiffeo p r hr).apply_symm_apply x
  have hn := norm_affineMap_sub p r hr.le ((affineDiffeo p r hr).symm x)
  rw [hx] at hn
  rw [hn] at h h'
  exact ⟨⟨_, by nlinarith, by nlinarith⟩, hx⟩

theorem exists_incoming_eq {i : Fin k} {x : D.region}
    (h : ‖x.1.1 - realPoint (D.point i)‖ < 8 * D.size i) : ∃ z, D.incoming i z = x :=
  let ⟨z, hz⟩ := exists_eq_affineMap (D.size_pos i) (x.2.2 i) h
  ⟨z, Subtype.ext hz⟩

theorem exists_outgoing_eq {x : D.region} (h : D.outer < ‖x.1.1‖) : ∃ z, D.outgoing z = x :=
  have h0 : ‖x.1.1 - realPoint 0‖ = ‖x.1.1‖ := by
    rw [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero]
  let ⟨z, hz⟩ := exists_eq_affineMap D.outer_pos (h0.symm ▸ h) (h0.symm ▸ x.2.1)
  ⟨z, Subtype.ext hz⟩

theorem isCompact_core : IsCompact ((⋃ i, D.incoming i '' {z | radius z < 2}) ∪
    ⋃ _ : Fin 1, D.outgoing '' {z | 4 < radius z})ᶜ := by
  have hr : Continuous radius := (continuous_subtype_val.comp continuous_subtype_val).norm
  have hc : IsOpen ((⋃ i, D.incoming i '' {z | radius z < 2}) ∪
      ⋃ _ : Fin 1, D.outgoing '' {z | 4 < radius z}) :=
    (isOpen_iUnion fun i => (isLocalDiffeomorph_of_coe_eq_affineMap (D.size_pos i)
      fun _ => rfl).isOpenMap _ (isOpen_lt hr continuous_const)).union <|
      isOpen_iUnion fun _ => (isLocalDiffeomorph_of_coe_eq_affineMap D.outer_pos
        fun _ => rfl).isOpenMap _ (isOpen_lt continuous_const hr)
  let K : Set Plane := Metric.closedBall 0 (4 * D.outer) ∩
    ({x | 0 ≤ x 0} ∩ ⋂ i, {x | 2 * D.size i ≤ ‖x - realPoint (D.point i)‖})
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right <|
    (isClosed_le continuous_const (by fun_prop)).inter <| isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hι : IsInducing fun x : D.region => x.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine ((hι.isCompact_preimage_iff fun x hx => ?_).2 hK).of_isClosed_subset hc.isClosed_compl
    fun x hx => ⟨?_, x.1.2, mem_iInter.2 fun i => ?_⟩
  · have h0 : ‖x‖ ≤ 4 * D.outer := mem_closedBall_zero_iff.1 hx.1
    refine ⟨⟨⟨x, hx.2.1⟩, ?_, fun i => ?_⟩, rfl⟩
    · show ‖x‖ < _
      linarith [D.outer_pos]
    · have h : 2 * D.size i ≤ ‖x - realPoint (D.point i)‖ := mem_iInter.1 hx.2.2 i
      show D.size i < ‖x - realPoint (D.point i)‖
      linarith [D.size_pos i]
  · refine mem_closedBall_zero_iff.2 (le_of_not_gt fun h => hx (.inr (mem_iUnion.2 ⟨0, ?_⟩)))
    obtain ⟨z, rfl⟩ := D.exists_outgoing_eq (x := x) (by linarith [D.outer_pos])
    rw [norm_outgoing, mul_comm, mul_lt_mul_iff_right₀ D.outer_pos] at h
    exact ⟨z, h, rfl⟩
  · show 2 * D.size i ≤ ‖x.1.1 - realPoint (D.point i)‖
    refine le_of_not_gt fun h => hx (.inl (mem_iUnion.2 ⟨i, ?_⟩))
    obtain ⟨z, rfl⟩ := D.exists_incoming_eq (i := i) (x := x) (by linarith [D.size_pos i])
    rw [norm_incoming, mul_comm, mul_lt_mul_iff_left₀ (D.size_pos i)] at h
    exact ⟨z, h, rfl⟩

theorem affineMap_apply_one (p r : ℝ) (hr : 0 ≤ r) (x : EuclideanHalfSpace 2) :
    (affineMap p r hr x).1 1 = p + r * x.1 1 := by
  show (realPoint p + r • x.1) 1 = _
  simp [realPoint]

theorem abs_eq_radius {p r : ℝ} (hr : 0 < r) {z : halfAnnulus}
    (h : (affineMap p r hr.le z.1).1 0 = 0) : |z.1.1 1| = radius z := by
  have h0 : z.1.1 0 = 0 := by
    have h' : (realPoint p + r • z.1.1) 0 = 0 := h
    simpa [realPoint, hr.ne'] using h'
  rw [radius, EuclideanSpace.norm_eq, Fin.sum_univ_two, h0]
  simp [Real.sqrt_sq_eq_abs]

theorem count_incoming {i : Fin k} {z : halfAnnulus} (h : (D.incoming i z).1.1 0 = 0) :
    D.count ((D.incoming i z).1.1 1) = if z.1.1 1 < 0 then i.castSucc else i.succ := by
  have hs := D.size_pos i
  have hz := abs_eq_radius hs h
  have h1 : 1 < |z.1.1 1| := hz ▸ z.2.1
  have h8 : |z.1.1 1| < 8 := hz ▸ z.2.2
  rw [show (D.incoming i z).1.1 1 = D.point i + D.size i * z.1.1 1 from
    affineMap_apply_one _ _ hs.le _]
  split_ifs with h0
  · rw [abs_of_neg h0] at h1 h8
    exact D.count_of_lt (by nlinarith) (by nlinarith)
  · rw [abs_of_nonneg (not_lt.1 h0)] at h1 h8
    exact D.count_of_gt (by nlinarith) (by nlinarith)

theorem count_outgoing {z : halfAnnulus} (h : (D.outgoing z).1.1 0 = 0) :
    D.count ((D.outgoing z).1.1 1) = if z.1.1 1 < 0 then 0 else Fin.last k := by
  have hs := D.outer_pos
  have h1 : 1 < |z.1.1 1| := (abs_eq_radius hs h).symm ▸ z.2.1
  rw [show (D.outgoing z).1.1 1 = 0 + D.outer * z.1.1 1 from affineMap_apply_one _ _ hs.le _,
    zero_add]
  split_ifs with h0
  · rw [abs_of_neg h0] at h1
    refine D.count_of_le fun i => ?_
    nlinarith [D.abs_add_le i, neg_abs_le (D.point i), D.size_pos i]
  · rw [abs_of_nonneg (not_lt.1 h0)] at h1
    refine D.count_of_forall_lt fun i => ?_
    nlinarith [D.abs_add_le i, le_abs_self (D.point i), D.size_pos i]

/-- The disc with an incoming boundary for each of the small half-discs and one outgoing boundary,
the free boundary labelled `a`, from left to right. -/
def family {L : Type u} {α : OpenClosedBoundary L} (hα : α.numClosed = 0) (D : HalfDiscs α.numOpen)
    (a : Fin (α.numOpen + 1) → L) (hs : ∀ i, α.src i = a i.castSucc) (ht : ∀ i, α.tgt i = a i.succ)
    (n : ℕ) : SurfaceFamily α (.interval (a 0) (a (Fin.last _))) n :=
  have := borderedRiemannSurface_opens D.region
  { numClosed_in := hα
    numClosed_out := rfl
    carrier := D.region
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface D.region n
    incoming := fun i _ => D.incoming i
    isCollar_incoming := fun i => isCollar_of_coe_eq_affineMap (D.size_pos i) (fun _ => rfl) n _
    tendsto_incoming := fun i _ => D.tendsto_incoming i
    incoming_ne := fun i j h _ => D.incoming_ne h
    outgoing := fun _ _ => D.outgoing
    isCollar_outgoing := fun _ => isCollar_of_coe_eq_affineMap D.outer_pos (fun _ => rfl) n _
    tendsto_outgoing := fun _ _ => D.tendsto_outgoing
    outgoing_ne := fun j j' h => absurd (Subsingleton.elim (α := Fin 1) j j') h
    radius_le_radius := fun i _ _ z w h => D.radius_le_radius h
    isCompact_core := fun _ => D.isCompact_core
    nonempty_freeBoundary := D.nonempty_freeBoundary
    label := fun x => a (D.count (x.1.1.1 1))
    isLocallyConstant_label := D.isLocallyConstant_count.comp a
    label_incoming := fun i _ z x hx => by
      have h := mem_boundary_iff.1 x.2
      rw [hx] at h ⊢
      rw [D.count_incoming h, apply_ite a, hs, ht]
    label_outgoing := fun _ _ z x hx => by
      have h := mem_boundary_iff.1 x.2
      rw [hx] at h ⊢
      rw [D.count_outgoing h, apply_ite a]
      rfl }

/-- Half-discs exist in any number. -/
def standard (k : ℕ) : HalfDiscs k where
  point i := 16 * (i : ℝ)
  size _ := 1
  outer := 16 * k + 1
  size_pos _ := one_pos
  outer_pos := by positivity
  abs_add_le i := by
    have h : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2.le
    rw [abs_of_nonneg (by positivity)]
    linarith
  add_le i j h := by
    have h : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    linarith

/-- One half-disc of radius `1` in a concentric one of radius `R`. -/
def concentric (R : ℝ) (hR : 1 ≤ R) : HalfDiscs 1 where
  point _ := 0
  size _ := 1
  outer := R
  size_pos _ := one_pos
  outer_pos := one_pos.trans_le hR
  abs_add_le _ := by simpa using hR
  add_le i j h := absurd h (by simp [Subsingleton.elim i j])

end HalfDiscs

/-- The strip of length `log R`, the half-annulus `1 < |z| < 8 R`. -/
def strip {L : Type u} (s t : L) (R : ℝ) (hR : 1 ≤ R) (n : ℕ) :
    SurfaceFamily (.interval s t) (.interval s t) n :=
  HalfDiscs.family (α := .interval s t) rfl (.concentric R hR) ![s, t]
    (fun i : Fin 1 => by fin_cases i; rfl) (fun i : Fin 1 => by fin_cases i; rfl) n

end StatementNotions.OpenModuli

end
